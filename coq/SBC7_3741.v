(* SBC7_3741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3741_00 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LF_1RE0RA_1LC1RG_1LD1LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3741_01 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LF_1RE0RA_1LC1RG_1LD1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3741_02 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LG_1RE0RA_0RF1RA_1LB---_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3741_03 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LG_1RE0RA_1LF1RA_---0LG_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3741_04 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LG_1RE0RA_1LF1RA_---0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3741_05 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LG_1RE0RA_1LF1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3741_06 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LG_1RE0RA_1LF1RA_---1RG_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3741_07 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LG_1RE0RA_1RF1RA_0LG---_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3741_08 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LG_1RE0RA_1RF1RA_1LB---_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3741_09 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD1LD_1RE---_1RF0LF_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3741_10 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD1LD_1RE0RA_1LF1RA_---0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3741_11 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD1LD_1RE0RA_1LF1RA_---0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3741_12 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0RG_---1RE_1LF1RF_1LA0RC_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3741_13 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD1RF_0LA1RE_0RG0RC_1RD---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3741_14 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
