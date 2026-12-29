(* SBC7_6661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6661_00 : ~halts (TM_from_str "1RB0RG_1LC0LA_0RF1RD_0LE1RE_1RC0LC_1LD1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6661_01 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RD0LD_0RE1LA_1LF1RC_0LC---_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6661_02 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RD0LD_1LB1RE_0RC0RF_1RA---_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111110 d1a=11111 *)
Lemma sbc7_6661_03 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LE1LD_1LC---_1RF1LA_0RA0LG_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0RE1RD_1RC---_1LF1RA_0LA0RG_0LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6661_04 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LE1LD_1LC---_1RF1LA_0RA0LG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0RE1RD_1RC---_1LF1RA_0LA0RG_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_6661_05 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LE1LD_1LC---_1RF1LA_0RA0RA_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0RE1RD_1RC---_1LF1RA_0LA0LA_0LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6661_06 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LE1LD_1LC---_1RF1LA_0RA0RA_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0RE1RD_1RC---_1LF1RA_0LA0LA_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6661_07 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LE1LD_1LC---_1RF1LA_1LG0RA_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0RE1RD_1RC---_1LF1RA_1RG0LA_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6661_08 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LD1LA_0LE1RD_1LF0RF_1RG---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RD1RA_0RE1LD_1RF0LF_1LG---_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_6661_09 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_1LC---_1RF1LA_0RA0LG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_1RC---_1LF1RA_0LA0RG_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6661_10 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_1LC---_1RF1LA_0RA0RA_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_1RC---_1LF1RA_0LA0LA_0LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_6661_11 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_1LC---_1RF1LA_0RA0RA_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_1RC---_1LF1RA_0LA0LA_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6661_12 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_1LC---_1RF1LA_1LC0RA_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_1RC---_1LF1RA_1RC0LA_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6661_13 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_1LC---_1RF1LA_1LG0RA_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_1RC---_1LF1RA_1RG0LA_0LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_6661_14 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_1LC---_1RF1LA_1LG0RA_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_1RC---_1LF1RA_1RG0LA_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.
