(* SBC7_14668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14668_00 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LD1LD_1RA1LE_0LB0LF_1LF0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RD1RD_1LA1RE_0RB0RF_1RF0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14668_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LF1RD_---0RE_1LC1RA_1RB0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14668_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LF1RD_---0RE_1LC1RA_1RE0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14668_03 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LG1RD_1LF1RE_0LC---_1RA0LD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14668_04 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD1LC_1RE0LF_1LC0RA_0LC1LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RD1RC_1LE0RF_1RC0LA_0RC1RE_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat E C F [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14668_05 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14668_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE1LD_1RA1RF_0RF0LF_---0LG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14668_07 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LF1LD_0RE0LB_0LB0RF_1RA0LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RF1RD_0LE0RB_0RB0LF_1LA0RE_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14668_08 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LF1LD_0RE0LD_0LB0RF_1RA0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RF1RD_0LE0RD_0RB0LF_1LA0RE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14668_09 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_0LE1RD_1LF0LB_0RA---_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14668_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RB1LD_0LE1RE_1LF0RC_1LA1LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LB1RD_0RE1LE_1RF0LC_1RA1RF_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14668_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0RG_0LC0LB_0RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0LG_0RC0RB_0LA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14668_12 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LE_0LC0LE_0RA1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RE_0RC0RE_0LA1RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14668_13 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LE_0LC0LE_0RA1LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RE_0RC0RE_0LA1RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14668_14 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0LB_1LE0RF_0RD1LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0RB_1RE0LF_0LD1RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
