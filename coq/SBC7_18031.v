(* SBC7_18031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18031_00 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD0RF_1RB0LG_1RB1LC_0LD1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD0LF_1LB0RG_1LB1RC_0RD1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18031_01 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD0RF_1RB0LG_1RB1LC_0LE1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD0LF_1LB0RG_1LB1RC_0RE1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18031_02 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_0LE0RG_1RB0LF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18031_03 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RF_1LA0RA_0RF0LG_1RC1LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F A [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18031_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1LF_1LA---_1LA1LA_1RG0RG_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18031_05 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA---_0RF0LG_1LD1RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18031_06 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA---_0RF1LG_1LD1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18031_07 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA---_0RF1LG_1LD1RA_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18031_08 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LA0RG_0RF1LD_1LD1RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18031_09 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LE---_0RG1LF_0LA0RB_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18031_10 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RB_1RE0LA_0RF1LG_1LA1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18031_11 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RB_1RE0LA_0RF1LG_1LC1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18031_12 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RB_1RE0LA_0RF1LG_1LG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18031_13 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_0LA1RG_0RC1LD_1RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_18031_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA0RG_---1LA_1LF1LB_0LA1LF_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA0LG_---1RA_1RF1RB_0RA1RF_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
