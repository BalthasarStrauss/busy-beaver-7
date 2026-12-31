(* SBC7_19386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19386_00 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RD_0LF0LE_1LD0LE_0RA0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19386_01 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RG_0RE0LD_1LF1RA_0LC---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19386_02 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0LB_1RD0RE_1LC1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19386_03 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0LG_1RE1LF_0RF1RA_1LC0RC_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0RG_1LE1RF_0LF1LA_1RC0LC_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19386_04 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RA_1LE0LB_1RF1LC_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LA_1RE0RB_1LF1RC_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19386_05 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RE_0RE0LB_1LF0RF_0LG1RD_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LE_0LE0RB_1RF0LF_0RG1LD_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19386_06 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RE_1LE0LB_1RF1LC_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LE_1RE0RB_1LF1RC_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19386_07 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0LE_0RF1RB_1LC1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19386_08 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0LE_0RF1RB_1LC1RD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19386_09 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0LE_0RF1RB_1LG1RD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19386_10 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0LE_0RF1RB_1LG1RD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19386_11 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0RB_0RF0LC_1LB1RD_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=011010 d1a=- *)
Lemma sbc7_19386_12 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_0RE0LA_1RF1RE_0RG0RE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19386_13 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_1RE0LA_0RF0RD_1RA1RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19386_14 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_0LG0LB_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_0RG0RB_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
