(* SBC7_1735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_1735_00 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1RE_1RA0RD_1LG1LC_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_1735_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1RE_1RA0RD_1LG1LC_1RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=- *)
Lemma sbc7_1735_02 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RA_1RA0RD_0RA1LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1735_03 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RA_1RA0RD_1LC0LG_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1735_04 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RA_1RA0RD_1LC1LG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1735_05 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RA_1RA0RD_1LC1LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1735_06 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RA_1RA0RD_1RF1LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_1735_07 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RE_1RA0RD_1LC1LG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_1735_08 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RE_1RA0RD_1LC1LG_1RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1735_09 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RE_1RA1RD_1LG0LC_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1735_10 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RE_1RA1RD_1RG0LC_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1735_11 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RE_1RA1RG_0LC1LF_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1735_12 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE1LD_1RA1RG_1LD0LC_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1735_13 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE1LD_1RA1RG_1LD1LA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1735_14 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE1LD_1RA1RG_1RD0LC_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
