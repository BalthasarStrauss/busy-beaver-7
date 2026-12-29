(* SBC7_7110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7110_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE1LC_1RB1LB_1RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA0RD_1RE1RC_1LB1RB_1LG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7110_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_0LE0RC_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_0RE0LC_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7110_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7110_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1RE---_1LG0LF_0LC1LE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1LE---_1RG0RF_0RC1RE_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7110_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RB0LD_1LE1LC_0RA1LB_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LB0RD_1RE1RC_0LA1RB_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_7110_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RB0LD_1LE1LC_1LF1LB_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LB0RD_1RE1RC_1RF1RB_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7110_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RB0LD_1LE1LC_1RB1LB_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LB0RD_1RE1RC_1LB1RB_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7110_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RB0LD_1LE1LC_1RB1LB_1RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LB0RD_1RE1RC_1LB1RB_1LG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7110_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RB1LD_0LE1LB_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LB1RD_0RE1RB_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_7110_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RC1LD_1LE0LC_0RA0LG_---1RE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LC1RD_1RE0RC_0LA0RG_---1LE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_7110_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RD1LB_1LC0LE_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LD1RB_1RC0RE_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7110_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RD1LD_0LE0LC_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LD1RD_0RE0RC_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_7110_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RD1LD_1LC0LE_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LD1RD_1RC0RE_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7110_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RF1LD_0LE0LB_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LF1RD_0RE0RB_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7110_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RF1LD_0LE1LC_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LF1RD_0RE1RC_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
