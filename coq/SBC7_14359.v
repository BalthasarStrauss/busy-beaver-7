(* SBC7_14359.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14359) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14359_00 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RD_0LE1RF_1RB1LC_0LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RB_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_14359_01 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD0LA_1LE0LF_1LA0LF_0LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD0RA_1RE0RF_1RA0RF_0RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [0;0;1;1;0;0] [0;0;1;0;0;1] [0;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14359_02 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD0RB_0LE1RF_1LD0LA_0RB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14359_03 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD0RB_0LE1RF_1LD0LA_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14359_04 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD0RB_0LE1RF_1LD0LA_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14359_05 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD0RB_0LE1RF_1LD0LA_0RB1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14359_06 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD0RB_0LE1RF_1LD0LA_0RB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14359_07 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD1RD_0LE0RF_1LA0LG_1RE---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14359_08 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1LE_0LC1RD_1RF0LF_0LA0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1RE_0RC1LD_1LF0RF_0RA0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14359_09 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1LE_0LC1RD_1RF0LF_0LA0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1RE_0RC1LD_1LF0RF_0RA0LB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14359_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_0LD1RA_0RE0RB_1LF1RC_0LA---_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14359_11 : ~halts (TM_from_str "1RB0LG_0RC1LD_0LD1RA_1RC0RE_1LF0RG_0LA---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_14359_12 : ~halts (TM_from_str "1RB0LG_0RC1LD_0RD0RE_1LD0LE_0LF0LE_1RG1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_0LD0LE_1RD0RE_0RF0RE_1LG1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14359_13 : ~halts (TM_from_str "1RB0LG_0RC1LD_0RD1RF_0LE0LA_1LF0LB_0RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_0LD1LF_0RE0RA_1RF0RB_0LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14359_14 : ~halts (TM_from_str "1RB0LG_0RC1LD_0RD1RF_0LE0LA_1LF0LB_0RA1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_0LD1LF_0RE0RA_1RF0RB_0LA1LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
