(* SBC7_19491.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19491) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19491_00 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LG_0RE0LD_0LB1RF_---0RG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RG_0LE0RD_0RB1LF_---0LG_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19491_01 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LG_0RE0LD_0LB1RF_---0RG_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RG_0LE0RD_0RB1LF_---0LG_1LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19491_02 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LG_0RE0LD_0LB1RF_---0RG_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RG_0LE0RD_0RB1LF_---0LG_1LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_19491_03 : ~halts (TM_from_str "1RB1LC_1LA0LG_1RD1LF_1LC1RE_0RC0RD_0RB1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1;0;1] [1;1;0;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19491_04 : ~halts (TM_from_str "1RB1LC_1LA0RA_0LD1LC_1RD1RE_0RG0RF_0RB0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19491_05 : ~halts (TM_from_str "1RB1LC_1LA0RA_0LD1LC_1RD1RE_1RG0RF_0RB0RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19491_06 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_1LE1RD_0LE0LF_0LB0LG_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_1RE1LD_0RE0RF_0RB0RG_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19491_07 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_1LE1RD_0LG0LF_1LG0RD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_1RE1LD_0RG0RF_1RG0LD_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19491_08 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_1LE1RD_1LB1LF_1LG0LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_1RE1LD_1RB1RF_1RG0RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19491_09 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD---_1LE1LF_0LB0LD_0RG1LE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1RD---_1RE1RF_0RB0RD_0LG1RE_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=011 d1a=011 *)
Lemma sbc7_19491_10 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD0LE_1RB1RD_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1RD0RE_1LB1LD_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=011 d1a=011 *)
Lemma sbc7_19491_11 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD0LE_1RB1RD_0LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1RD0RE_1LB1LD_0RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19491_12 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD---_1LE1RD_1LG1LF_0RD1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD---_1RE1LD_1RG1RF_0LD1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19491_13 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD---_1LE1RD_1RD1LF_0LB1LG_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD---_1RE1LD_1LD1RF_0RB1RG_1LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19491_14 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD0RF_1LG1RE_1RC0LC_0LD---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
