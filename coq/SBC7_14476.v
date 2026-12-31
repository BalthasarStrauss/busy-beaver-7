(* SBC7_14476.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14476) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14476_00 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RE_1RC1LB_---1RF_1RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14476_01 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RF_0LD0RE_1LA1LG_---1RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14476_02 : ~halts (TM_from_str "1RB0RA_0RC1LB_0RD1RF_0LD0RE_1LA1LG_---1RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14476_03 : ~halts (TM_from_str "1RB0RA_0RC1LB_1LD1RG_0LE0LE_0LA0LF_1LE---_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RB_1RD1LG_0RE0RE_0RA0RF_1RE---_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14476_04 : ~halts (TM_from_str "1RB0RA_0RC1LB_1LD1RG_0LE0LE_0LA0LF_1LE---_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RB_1RD1LG_0RE0RE_0RA0RF_1RE---_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14476_05 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD1RG_0LE0LE_0LA0LF_1LE---_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD1LG_0RE0RE_0RA0RF_1RE---_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14476_06 : ~halts (TM_from_str "1RB0RA_0RC1LD_0LD0RE_1RE1RG_1RF1LG_1LG0LA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14476_07 : ~halts (TM_from_str "1RB0RA_0RC1LD_0RD0LA_1LE0RE_0LF0LD_1LG---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_14476_08 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_0RF0LE_0LA1LE_0RG1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_0LF0RE_0RA1RE_0LG1LB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_14476_09 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_0RF0LE_0LA1LE_1RG1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_0LF0RE_0RA1RE_1LG1LB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_14476_10 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_1RF0LE_0LA1LE_0RG0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_1LF0RE_0RA1RE_0LG0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1101 d1a=01 *)
Lemma sbc7_14476_11 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RF_---0LE_0LA1LE_1LC1RG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LF_---0RE_0RA1RE_1RC1LG_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0;1] [1] [1;0;1;1] [1;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_14476_12 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RF_---0LE_0LA1LE_1RG0LE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LF_---0RE_0RA1RE_1LG0RE_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14476_13 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RG_1LG0LE_0LA0LF_1LE---_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LG_1RG0RE_0RA0RF_1RE---_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_14476_14 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_0RF0LE_0LA1LE_1RG1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_0LF0RE_0RA1RE_1LG1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
