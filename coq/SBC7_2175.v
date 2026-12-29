(* SBC7_2175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE0LD_1RF0RB_0RE0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE0LD_1RF0RB_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE0LD_1RF0RB_0RE1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE0LD_1RF0RB_0RE1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE0LD_1RF0RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE0LD_1RF1RB_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE0LD_1RF1RB_0RE1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE0LD_1RF1RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE1LD_1LD1RF_0RA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2175_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LB_1RE1LD_1RF1RF_0RA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_2175_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LD_1LE---_1LF1LF_1LB1LC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD0RD_1RE---_1RF1RF_1RB1RC_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2175_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LD_1LE0RD_1RF0LC_0RA0RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2175_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LD_1LE0RD_1RF0LC_1RA0RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2175_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RA_0RE0LF_1LF1RG_1LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD0LA_0LE0RF_1RF1LG_1RA---_1RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_2175_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RF_1LE0RD_1RC1LF_0RA0RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
