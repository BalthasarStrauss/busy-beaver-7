(* SBC7_12407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12407_00 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE0LD_0LB0LD_1RF1RC_0RE0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12407_01 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE0LD_0LB0LD_1RF1RC_0RE0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12407_02 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE0LD_0LB0LD_1RF1RC_0RE0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12407_03 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE0LD_0LB0RB_1RA0RF_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12407_04 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE0LD_1LB0LD_1RF1RE_0RE0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12407_05 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE0LD_1LB0LD_1RF1RE_0RE0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12407_06 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE1LD_0LB0LC_0LF0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12407_07 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE1LD_0LB0LF_1LD0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12407_08 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE1LD_0LB1LD_1LD0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12407_09 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE1LD_0LB1RB_1LD0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12407_10 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE1RD_0LB1LD_1LD0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12407_11 : ~halts (TM_from_str "1RB1RG_1LC1LD_---0RD_1LF1RE_0RD0RG_1LA0LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_---0LD_1RF1LE_0LD0LG_1RA0RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12407_12 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LD0LB_0LE0RF_1LA0LG_---1RA_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RD0RB_0RE0LF_1RA0RG_---1LA_0RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12407_13 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LD0LB_0LE0RF_1RA0LG_---1RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RD0RB_0RE0LF_1LA0RG_---1LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12407_14 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LD0LB_0LE0RF_1RA0LG_---1RA_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RD0RB_0RE0LF_1LA0RG_---1LA_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
