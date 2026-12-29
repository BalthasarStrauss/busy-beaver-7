(* SBC7_2078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_0LB1RF_1LC1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_0LB1RF_1LC1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2078_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_1LC0LB_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_1LC0LB_1RF0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2078_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_1LC0LB_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_1LC0LB_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_1LC0LB_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_2078_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LD_0LE0LC_1RF1RB_1RG---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=111110 d1a=11101 *)
Lemma sbc7_2078_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LE_1RA0LB_1RF1LC_1RG---_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1;1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=101 *)
Lemma sbc7_2078_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LE_1RA0LB_1RF1LC_1RG---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2078_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LF_0LE---_1RA1RC_1LG0RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RF_0RE---_1LA1LC_1RG0LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LG_1LB0LC_---1RF_1RC0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LG_1LB0LG_---1RF_1RC0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LG_1LB1LB_---1RF_1RC0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2078_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LG_1LB1RA_---1RF_1RC0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
