(* SBC7_1605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_1605_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_---0LD_1LE1LG_1RF1LA_1RA0LE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_---0RD_1RE1RG_1LF1RA_1LA0RE_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011110 d1=111110 d1a=1 *)
Lemma sbc7_1605_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_0LE0LA_1LF0RG_1LA1RE_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_---1RD_0RE0RA_1RF0LG_1RA1LE_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1605_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RA_1RF0LB_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1605_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RA_1RF0RG_0RB1RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1605_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RA_1RF1RC_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1605_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RA_1RF1RG_0LE1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1605_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RA_1RF1RG_0RB1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1605_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RA_1RF1RG_0RB1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1605_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RD_1RF1RC_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1605_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RG_1RF0LB_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1605_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA0RG_1RF1RC_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1605_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RA1LA_1RF0LB_0RB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=11111 *)
Lemma sbc7_1605_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RE1RG_0LF1RF_0RB1RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1605_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA1LD_1RE1LD_1RF1RB_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1605_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA1LD_1RE1LD_1RF1RB_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
