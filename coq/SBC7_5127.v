(* SBC7_5127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_5127_00 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD---_1LE0RA_1RB0LF_1LG0RB_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5127_01 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD---_1LE0RA_1RB0LF_1LG0RC_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5127_02 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD---_1LE0RA_1RB0LF_1LG1RB_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5127_03 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD---_1LE0RE_1LG0LF_1LE1RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5127_04 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD0LF_1LE0RB_1LC1LD_0LG0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LC_1LD0RF_1RE0LB_1RC1RD_0RG0LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5127_05 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD0LF_1LE0RB_1LC1LD_0LG1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LC_1LD0RF_1RE0LB_1RC1RD_0RG1LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5127_06 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD1LF_1LE0RA_0LG0RC_0LE---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5127_07 : ~halts (TM_from_str "1RB0RC_0LA1RD_1LD---_0LE0RA_1LF0RG_1RD0LG_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5127_08 : ~halts (TM_from_str "1RB0RC_0LA1RD_1LD---_0LE0RA_1LF0RG_1RD0LG_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5127_09 : ~halts (TM_from_str "1RB0RC_0LA1RD_1LD---_0LE0RA_1LF0RG_1RD0LG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5127_10 : ~halts (TM_from_str "1RB0RC_0LA1RD_1LD---_0LE0RA_1LF0RG_1RD0LG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5127_11 : ~halts (TM_from_str "1RB0RC_0LA1RD_1RD0LD_1LE1RF_---0LF_0RG1LG_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5127_12 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5127_13 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5127_14 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
