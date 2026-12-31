(* SBC7_11128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11128_00 : ~halts (TM_from_str "1RB1RC_1LC0RD_---0LD_0RE1LG_1LF0RA_1RC1RA_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11128_01 : ~halts (TM_from_str "1RB1RC_1LC0RD_---1RD_1RG1LE_1RE0LF_1LA1LE_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11128_02 : ~halts (TM_from_str "1RB1RC_1LC0RD_---1RD_1RG1LE_1RE0LF_1LA1LE_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11128_03 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LF0LD_0RE1LG_1LC0RF_1LA0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LD_0RF0RD_0LE1RG_1RC0LF_1RA0RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11128_04 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LF0RB_0RE0LB_1RC0RE_0LG0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11128_05 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LF0RB_0RE0LF_1RC0RE_0LG0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11128_06 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LF0RB_1RE0LB_1LA1RG_0RD1LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11128_07 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LF1RD_1LF0RE_1RC0RG_0LA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11128_08 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LF1RD_1LF0RE_1RC0RG_0LA0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11128_09 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LF1RD_1LF0RE_1RC1RG_0LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11128_10 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LF1RD_1LF0RE_1RC1RG_0LA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_11128_11 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA0LD_0RE1LE_0LF0LG_1RA1RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11128_12 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA0LG_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11128_13 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA0LG_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11128_14 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA0LG_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
