(* SBC7_19516.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19516) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19516_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_---1RE_1RD0LF_1RA0RG_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_---1LE_1LD0RF_1LA0LG_0LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19516_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_---1RE_1RD0LF_1RA0RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_---1LE_1LD0RF_1LA0LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19516_02 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_---0RE_1LF0RF_0LA0RA_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_---0LE_1RF0LF_0RA0LA_0LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19516_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_---0RE_1LF0RF_0LA0RA_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_---0LE_1RF0LF_0RA0LA_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19516_04 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_---0RE_1LF0RF_0LA0RG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_---0LE_1RF0LF_0RA0LG_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19516_05 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LE_1RG1LE_---0RF_0LG0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB0RE_1LG1RE_---0LF_0RG0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19516_06 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LG_1RF0LE_0RF0RE_0LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB0RG_1LF0RE_0LF0LE_0RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19516_07 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LD1LG_0LE0LC_1LA0RF_1RE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RD1RG_0RE0RC_1RA0LF_1LE1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19516_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RC0LD_0LE0RB_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19516_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LD_0RG1LB_---0RF_1LG0RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RD_0LG1RB_---0LF_1RG0LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19516_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LD_1RB1LB_---0RF_1LG0RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RD_1LB1RB_---0LF_1RG0LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19516_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LD_1RB1LB_---0RF_1LG0RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RD_1LB1RB_---0LF_1RG0LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19516_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LD_1RC1LB_---0RF_1LG0RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RD_1LC1RB_---0LF_1RG0LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19516_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LF_0LE0LB_1RD0RA_1LG1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RF_0RE0RB_1LD0LA_1RG1RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19516_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_0RB1LA_1RA1RF_---0LG_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
