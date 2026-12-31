(* SBC7_17289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17289_00 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA0LA_0RE0RB_1RF1LC_0LE---_0LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17289_01 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA0LA_0RE0RB_1RF1LC_1LG---_0LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17289_02 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA0RA_1LB0RE_0LF---_1LC0RD_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17289_03 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RA_1LE1RF_1RC0LD_0LB0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17289_04 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RA_1LE1RF_1RC0LD_1LE0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17289_05 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD0RG_0LE0RA_0LF0RC_1RF1RD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=01110 d1=01010 d1a=- *)
Lemma sbc7_17289_06 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1RA_0LE0RB_1LF0LB_1LB1LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;1;1;1;0] [0;1;0;1;0] [1;0;1;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17289_07 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1RB_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17289_08 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LE_0LE---_1LF0LC_1RA0RC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17289_09 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD0LF_1RE0LF_1LF---_1LC0RA_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [1] [0;1] [1] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17289_10 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD0LF_1RE1LB_1LF---_1LC0RA_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [1] [0;1] [1] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17289_11 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD0RD_1RE0LA_0RF0LE_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17289_12 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17289_13 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17289_14 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_0LE0RC_0LF0LD_1RF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
