(* SBC7_7776.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7776) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=11 d1a=1 *)
Lemma sbc7_7776_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RF0RB_1RA0LB_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=11 d1a=1 *)
Lemma sbc7_7776_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RF0RB_1RA0LB_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=11 d1a=1 *)
Lemma sbc7_7776_02 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RF0RB_1RA0LB_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=11 d1a=1 *)
Lemma sbc7_7776_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RF0RB_1RA0LB_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=11 d1a=1 *)
Lemma sbc7_7776_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RF0RB_1RA0LG_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7776_05 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF0LD_0RE0RB_1RF1RG_1LA1LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_06 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF1RB_1LE0RE_0LA0RG_1LD0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_0RF1LB_1RE0LE_0RA0LG_1RD0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF1RB_1LE0RE_0LA0RG_1LD0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_0RF1LB_1RE0LE_0RA0LG_1RD0RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD0LC_1RE0LE_1LA0RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD0LC_1RE0LE_1LA0RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD0LC_1RE0LE_1LA0RF_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD1RB_1RE0LE_1LA0RF_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_12 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD1RB_1RE0LE_1LA0RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_13 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD1RB_1RE0LE_1LA0RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7776_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD1RB_1RE0LE_1LA0RF_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
