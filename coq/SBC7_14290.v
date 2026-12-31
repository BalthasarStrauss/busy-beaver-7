(* SBC7_14290.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14290) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14290_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LF_0LD1LE_0LA1LE_1LE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RF_0RD1RE_0RA1RE_1RE0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_14290_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1LE1RA_0LA1LC_1RD1LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14290_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1RE0LD_0LA---_1LA1RF_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14290_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1RE0LF_0LA---_1LA1RF_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14290_04 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1RE0LF_0LD---_1LA1RF_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14290_05 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1RE1RG_0LA---_1LA1RF_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14290_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RE_0LE0LC_1LA0RD_0LE1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14290_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RE_0LE0LE_1LA1RF_1LC1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14290_08 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RE_1LC0LE_1LA1RF_1LC1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14290_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1LB_1LD1LE_---1RF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1RB_1RD1RE_---1LF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14290_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1LB_1LD1RE_---1LF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1RB_1RD1LE_---1RF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14290_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1LB_1LE---_1LF---_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1RB_1RE---_1RF---_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14290_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1LE_1LE---_1LF0RG_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1RE_1RE---_1RF0LG_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14290_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE0RA_0LA1RA_0RA1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14290_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RA_0LA1LC_1RD1LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
