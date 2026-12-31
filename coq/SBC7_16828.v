(* SBC7_16828.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16828) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_00 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RG_1LE0RB_1RC1LA_0LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_01 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RG_1LE0RB_1RC1LA_0RC0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_02 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RG_1LE0RB_1RC1LA_0RC1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16828_03 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RG_1LE0RB_1RC1LA_1LE0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_04 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD0RG_1LE0RB_1RC1LA_1LE1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16828_05 : ~halts (TM_from_str "1RB1RD_0RC0LF_0RD0LD_1LE1RG_0LF0RC_0LA0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16828_06 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RA_1LE---_1LA0RB_0LG1RA_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_07 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE1RB_0RF1LC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE1LB_0LF1RC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_08 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RD_0LE1RB_0RF1LC_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0LD_0RE1LB_0LF1RC_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_09 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD1RA_0LE---_0RB1RF_1LG0RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_10 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD1RB_0LE0LD_1RG0LF_1RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD1LB_0RE0RD_1LG0RF_1LC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16828_11 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD1RE_0LE0LE_0RG1LA_---1RC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16828_12 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_---0LA_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16828_13 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_0LA0LA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16828_14 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_0LB0LA_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
