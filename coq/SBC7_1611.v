(* SBC7_1611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1611_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA1RG_0RA1RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1611_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LG_0LC0LB_1RA1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1611_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LG_0LC1LG_1RA1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1611_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1RF_1RA1RC_0LA1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1611_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF1LD_1LA1RG_1RB1LF_0LD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF1RD_1RA1LG_1LB1RF_0RD1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1611_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA0LF_1RA0LB_1LC---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1611_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA0LF_1RA0LB_1LC---_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1611_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA0LF_1RA0LF_1LC---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1611_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA0LF_1RA0LF_1LC---_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1611_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA0LF_1RA1LG_1LC---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1611_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA0RG_0RA---_0LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1611_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA1LG_0RE---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1611_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA1RG_0RA---_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1611_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0RB---_1RB0RF_1RB1LG_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_0LB---_1LB0LF_1LB1RG_0RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1611_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0RB---_1RB1LF_1RE0LG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_0LB---_1LB1RF_1LE0RG_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
