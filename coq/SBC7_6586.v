(* SBC7_6586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6586_00 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LC_0LE1RB_0LF1LE_1RC1RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6586_01 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LC_1LD1RE_---0LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_6586_02 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LC_1LE---_1LG0LF_1LA1LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0RC_1RE---_1RG0RF_1RA1RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6586_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_0RE0LF_1LC---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6586_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_0RE1RG_0LF---_1LC1LF_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6586_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_0RE1RG_0LF---_1LC1LF_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6586_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_0LF---_1RG1LF_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6586_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_1LF---_1RA1LF_0LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_6586_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_1LF1RC_1RA1LE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6586_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0LE_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6586_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RA_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6586_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RB_---1LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6586_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RB_---1RF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6586_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RC_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6586_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RF_1LC1LB_0RE0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
