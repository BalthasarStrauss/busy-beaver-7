(* SBC7_18033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18033_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RE_0LA0LF_1RA1LD_0RE---_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18033_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RE_0LA0RA_1RF0LB_0RD---_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18033_02 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RE_0LA0RF_1RF0LB_0RD1LD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18033_03 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RE_0LA0RF_1RF0LB_0RD1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18033_04 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RE_0LA1RA_1RA0RF_0LC---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18033_05 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RE_0LA1RA_1RF1LD_0LD---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18033_06 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RA_1LA0RC_1LF0RA_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LA_1RA0LC_1RF0LA_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18033_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_0LA0RE_0RF1LD_1LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18033_08 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0LA---_0RF0LE_1LD1RA_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18033_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0LA0RB_0RF0LE_1LD1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18033_10 : ~halts (TM_from_str "1RB0LE_0RC1RC_0LD0RD_1RE0LA_0RF1LG_1LG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18033_11 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RE_0LA0RG_1RF0LB_0RD---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18033_12 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD---_1LA0RF_1LA1RE_0LB1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18033_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_1LA1RF_0LA1RC_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18033_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_1LA1RF_0LA1RD_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
