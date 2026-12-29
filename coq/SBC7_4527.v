(* SBC7_4527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_4527_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LB_1LE0RF_0LF0RF_1LA0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_4527_01 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LB_1LE0RF_0LF1LC_1LA0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4527_02 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LB_1LE1RA_0LF---_0LA0RE_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4527_03 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1RF_0RE0LC_1LF---_1LB0LA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4527_04 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1RF_0RE0RE_1LF---_1LB0LA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4527_05 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1RF_0RE1LG_1LF---_1LB0LA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4527_06 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1RF_1LC0RE_1LF---_1LB0LA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4527_07 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4527_08 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LC1RD_0RB1RE_0RF0LG_0LG---_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4527_09 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LE_---0LE_1LA1RF_0RB0LC_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RE_---0RE_1RA1LF_0LB0RC_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4527_10 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LE_---0LE_1LA1RF_0RB0LD_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RE_---0RE_1RA1LF_0LB0RD_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4527_11 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LF_1RF0LE_1LA1LF_1LE0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RF_1LF0RE_1RA1RF_1RE0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4527_12 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_---0LE_1LA1RF_0RB0LD_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_---0RE_1RA1LF_0LB0RD_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4527_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_---0LE_1LA1RF_0RD0LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_---0RE_1RA1LF_0LD0RD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4527_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_---0LE_1LA1RF_0RD0LD_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_---0RE_1RA1LF_0LD0RD_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
