(* SBC7_14948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_14948_00 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RF_0LF0LA_0LD---_1RA0LG_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14948_01 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD---_1LE0LD_1RB0LF_1LG1LD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD---_1RE0RD_1LB0RF_1RG1RD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14948_02 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0LF_0LE1RG_---0LF_0RG1LF_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14948_03 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1LB_1RE0LE_0RF1RG_1LG1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14948_04 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1LB_1RE0LE_1RF0LG_1LG0LB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14948_05 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1LE_0LE---_0LG1RF_0LC0LG_1RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E F [1] [0] [1;1;1] [0] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01110 d1=11110 d1a=1 *)
Lemma sbc7_14948_06 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1RD_1RE0RB_0LF1LG_1RB1LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;0;1;1] [0] [0;1;1;1;0] [1;1;1;1;0] [0;0;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001001 d1=001011 d1a=- *)
Lemma sbc7_14948_07 : ~halts (TM_from_str "1RB0RE_1RC0RB_0RD1LB_1LE0RA_0LF---_1RB0LG_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;1;0] [1] [0;0;1;0;0;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14948_08 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RA_0LF0LA_0LD---_0LG0RC_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_14948_09 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RA_0LF0LA_0LD---_0LG0RC_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14948_10 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RA_1RF0LA_0LF---_1LG0LB_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14948_11 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD---_1RE1LE_0RF0LE_1LC1RG_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14948_12 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1LA_1RE0LD_0RF1RB_0LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14948_13 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RF_1LA0RE_0RC0LC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14948_14 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RF_1LA0RE_0RC0LC_0RD1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
