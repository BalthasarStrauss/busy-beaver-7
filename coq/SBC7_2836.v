(* SBC7_2836.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2836) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2836_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1LB1LE_1RC1LG_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LE_1RB1RE_1LC1RG_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2836_01 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1LB1LE_1RC1RG_0LA1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LE_1RB1RE_1LC1LG_0RA1LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0LG_0RA0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0LG_0RA1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0LG_0RA1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0LG_0RA1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA0LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA1RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RE_0RA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2836_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RE_0RA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
