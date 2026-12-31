(* SBC7_8429.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8429) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_8429_00 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0LA_1LE0LA_1RF1RE_1RB0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_8429_01 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0LA_1LE0LA_1RF1RE_1RB1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8429_02 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0LD_0LE0RA_1RB1LF_0LB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD0RD_0RE0LA_1LB1RF_0RB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8429_03 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RB_1RE0LD_1RF0LA_0RE1LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8429_04 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RB_1RE0LD_1RF0LA_0RE1LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8429_05 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RB_1RE0LD_1RF0LA_0RE1LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_06 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_07 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_08 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_09 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_10 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_11 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8429_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
