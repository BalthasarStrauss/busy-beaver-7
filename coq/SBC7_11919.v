(* SBC7_11919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11919_00 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA1LD_1LE1LG_1LC0LB_0RD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LA1RD_1RE1RG_1RC0RB_0LD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11919_01 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF1LD_1LE0LE_0RF1LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LF1RD_1RE0RE_0LF1RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11919_02 : ~halts (TM_from_str "1RB1RF_0LC1RC_0RD0LC_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11919_03 : ~halts (TM_from_str "1RB1RF_0LC1RC_0RF1LD_0LE0LG_1LA0LB_1LB1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_0LF1RD_0RE0RG_1RA0RB_1RB1LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11919_04 : ~halts (TM_from_str "1RB1RF_0LC1RC_0RG1RD_1LE---_1RG0LF_0LG1LE_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11919_05 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LB0RE_---0LF_1RG0RD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11919_06 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LB0RE_---1LB_1RG0RD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11919_07 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LB0RE_---1LB_1RG1RD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11919_08 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LB1RE_---0LF_1RG0RD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11919_09 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LB1RE_---0LF_1RG0RD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11919_10 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LB1RE_---0LF_1RG0RD_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11919_11 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LB1RE_---0LF_1RG0RD_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11919_12 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LB1RE_---0LF_1RG0RD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11919_13 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RD0RB_1RE0LE_1LA0RC_---1LG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11919_14 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE1LD_0LC0RF_0RA---_0RG0LA_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
