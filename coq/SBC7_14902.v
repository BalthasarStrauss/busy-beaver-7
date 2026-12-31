(* SBC7_14902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_14902_00 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LB_1LE0LA_1LF1RG_0RE---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RC_0RD1RB_1RE0RA_1RF1LG_0LE---_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14902_01 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LC_1RD1RA_0LF1RF_0RG0LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14902_02 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LC_1RD1RA_1RA1RF_0RG0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14902_03 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LC_1RD1RA_1RA1RF_0RG0LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14902_04 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LC_1RD1RA_1RA1RF_0RG0LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14902_05 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LC_1RD1RA_1RA1RF_0RG0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14902_06 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LC_1RD1RA_1RA1RF_1RG0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14902_07 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LC_1RD1RA_1RA1RF_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14902_08 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LC_1RD1RA_1RA1RF_1RG0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=1 *)
Lemma sbc7_14902_09 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1RE0LF_1RF0RA_1RG1LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14902_10 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RE0LD_0RB1RG_0RF1LB_0LB1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14902_11 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RE0LD_1LB1RD_1RF1LD_1RA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14902_12 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RE1RD_0RB1LB_0LF0RA_1LG1LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14902_13 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LB1RC_1RE1LE_0RF0LG_1RA0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14902_14 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1LE0RC_1RF0LB_0LB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RD0RD_1RE0LC_1LF0RB_0RB1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.
