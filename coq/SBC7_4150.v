(* SBC7_4150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_00 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_0RA0LD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_0LA0RD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_1LA0LD_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_1RA0RD_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_1LA0LD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_1RA0RD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_1LA0LD_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_1RA0RD_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LF1LE_1LA0LD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RF1RE_1RA0RD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_0RA0LD_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_1RF1RE_0LA0RD_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_0RA0LD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_1RF1RE_0LA0RD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_0RA0LD_1LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_1RF1RE_0LA0RD_1RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_0RA0LD_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_1RF1RE_0LA0RD_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_0RA0LD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_1RF1RE_0LA0RD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4150_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_1LA0LD_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_1RF1RE_1RA0RD_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4150_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_1LA0LD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_1RF1RE_1RA0RD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
