(* SBC7_6869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6869_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_1LE1LD_---0LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6869_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_1RE---_0LE0LC_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6869_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_1RE0LC_0LD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6869_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_1RE0LC_1LD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6869_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_1RE1LC_0LD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6869_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LG_0RE1LB_1LF1RC_0LC---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6869_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LD_0LC1RE_---0LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6869_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LD_0LE1RE_---0LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6869_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LE_0RE0RG_0LF0LF_1LC0LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_6869_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LE_0RE0RG_1LD0LF_1LC0LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_6869_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LE_1LE---_1LG0LF_1LA1LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1RE_1RE---_1RG0RF_1RA1RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6869_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LG_0LE---_0LC0LF_1RA1LF_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_6869_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RF_0LE0LC_0LA0LF_1RA0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_6869_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RF_0LE0LC_0LA0LF_1RA0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_6869_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RF_0LE0LF_0LA0LF_1RA0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.
