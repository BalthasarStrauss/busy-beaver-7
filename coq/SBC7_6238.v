(* SBC7_6238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6238_00 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_1LF---_0RD1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_1RF---_0LD1LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6238_01 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_1LF---_0RD1RG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_1RF---_0LD1LG_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6238_02 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_1LF0RA_0RG1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_1RF0LA_0LG1LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6238_03 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LF1LD_1LE1LD_1LA0LG_1RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RF1RD_1RE1RD_1RA0RG_1LE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6238_04 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LF1RD_1LE1LD_1LA0LG_1RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RF1LD_1RE1RD_1RA0RG_1LE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6238_05 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RA1LD_1LE1LB_1LA0LG_1RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LA1RD_1RE1RB_1RA0RG_1LE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6238_06 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RA1LD_1LE1LD_1LA0LG_1RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LA1RD_1RE1RD_1RA0RG_1LE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6238_07 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RA1RD_1LE1LD_1LA0LG_1RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LA1LD_1RE1RD_1RA0RG_1LE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6238_08 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_0LE0LC_1LF1RA_1RA1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_0RE0RC_1RF1LA_1LA1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_6238_09 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_---0LF_0RD1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_---0RF_0LD1LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6238_10 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_---0LF_0RD1RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_---0RF_0LD1LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6238_11 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_---0RA_0RD0RG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_---0LA_0LD0LG_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_6238_12 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_---0RA_0RD1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_---0LA_0LD1LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6238_13 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_---0RA_0RD1RG_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_---0LA_0LD1LG_1RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_6238_14 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_---1LF_0RD1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_---1RF_0LD1LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.
