(* SBC7_10821.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10821) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10821_00 : ~halts (TM_from_str "1RB1RC_0LA1RC_1RD0RG_0RE0LF_1LB---_0LG1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10821_01 : ~halts (TM_from_str "1RB1RC_0LA1RC_1RD0RG_0RE0LF_1LC---_0LG1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10821_02 : ~halts (TM_from_str "1RB1RC_0LA1RC_1RD0RG_1RE0LF_0LD---_0LG1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10821_03 : ~halts (TM_from_str "1RB1RC_0LA1RC_1RD0RG_1RE0LF_0LF---_0LG1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10821_04 : ~halts (TM_from_str "1RB1RC_0LA1RD_0RD---_0LE0RA_1RF0RC_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10821_05 : ~halts (TM_from_str "1RB1RC_0LA1RE_0LC0LD_1LA1LD_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10821_06 : ~halts (TM_from_str "1RB1RC_0LA1RE_0RD0LE_1LE1RB_0LF---_1RB1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_0LD0RE_1RE1LB_0RF---_1LB1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10821_07 : ~halts (TM_from_str "1RB1RC_0LA1RE_0RD0LE_1LE1RB_0LF---_1RC1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_0LD0RE_1RE1LB_0RF---_1LC1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_10821_08 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LA1LD_1RD0LC_1RF---_0RG0RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10821_09 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD---_0LF1RE_0RG0RC_0RA1LG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_10821_10 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LE_0LE0LC_0RF0RG_1RB0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10821_11 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_0RB1LC_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10821_12 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_0RB1LC_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10821_13 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_0RB1LC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10821_14 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_0RB1LC_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
