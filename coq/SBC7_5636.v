(* SBC7_5636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5636_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE0RA_0RB---_1LF0LB_1RB0LE_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5636_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE0RA_0RB---_1LF0LB_1RB0LE_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5636_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE0RA_0RB---_1LF0LB_1RB0LE_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5636_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE0RA_0RB---_1LF0LB_1RB0LE_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_---0LE_0RB0RE_1LA0LB_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_---0LE_0RB0RE_1LA0LB_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB0LE_0RB---_1LA0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB0LE_0RB---_1LA0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB0LE_0RB---_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB0LE_0RB---_1LA0LF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB1LE_0LF---_1LA0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB1LE_0LF---_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5636_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF1RD_---0LE_0RB0RE_1LA0LB_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5636_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_0LE---_1LF0RC_0LC0LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_0RE---_1RF0LC_0RC0RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5636_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_0LE---_1LF1LA_0LC0LE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_0RE---_1RF1RA_0RC0RE_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
