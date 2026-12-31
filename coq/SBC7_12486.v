(* SBC7_12486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12486_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1RE0LF_1LE0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12486_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1RE0LF_1RC0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12486_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1RE0LF_1RC0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_12486_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RE_0LA0LE_1RA0LF_1RE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12486_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RE_0LA0LE_1RA1LF_1RC0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12486_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RE_0LA0LE_1RA1LF_1RC0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12486_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12486_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12486_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1RF_0LE0LG_0LF---_1RA1LD_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12486_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1RF_0LE0LG_0LF---_1RA1LD_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12486_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1RF_1LE0LF_1RE0LD_1RA1LE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12486_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1RF_1LE0LF_1RE0LD_1RA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12486_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1RG_1LE---_1LF0LE_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12486_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1RG_1RE0LE_1LF---_0LA1LF_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12486_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LD_1RF1RE_0LE1LC_0LD0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
