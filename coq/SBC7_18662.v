(* SBC7_18662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18662_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LD_0RA1LA_1LF0LD_0RD---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18662_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LD_0RA1LA_1LF0LD_1RB---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18662_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RE_1RG1LF_0RF0LD_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_18662_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LD_0LA1RE_0RB0LF_1RG0RF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_18662_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LD_0LA1RE_0RB1LF_0LD0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18662_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RC_1LA0RE_1RC1LF_0RF0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18662_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RG_0LA---_1LA1RF_1LA0RB_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18662_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RG_1LA0RE_1RC1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18662_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RG_1LA1RD_---1LF_0LD0RB_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18662_09 : ~halts (TM_from_str "1RB0LF_0LB0LC_1RD1LE_0RE0LA_1LF0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0RC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18662_10 : ~halts (TM_from_str "1RB0LF_0LB0RC_0RD0LG_1LE1RF_0LF1RA_1RC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18662_11 : ~halts (TM_from_str "1RB0LF_0LB0RC_0RD1LG_1LE1RF_0LF1RA_1RC1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18662_12 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD1RE_0LE0RF_1RF0LA_0RC1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18662_13 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LE_0RE0LA_1LF0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18662_14 : ~halts (TM_from_str "1RB0LF_0LB1LC_0RD---_1RG1LE_1LF0RF_0LD0LC_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1RC_0LD---_1LG1RE_1RF0LF_0RD0RC_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
