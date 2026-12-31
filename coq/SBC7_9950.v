(* SBC7_9950.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9950) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9950_00 : ~halts (TM_from_str "1RB1LF_1LC---_1RF0LD_1LE1LC_1RA1RG_1RE1RE_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9950_01 : ~halts (TM_from_str "1RB1LF_1LC---_1RF1RD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9950_02 : ~halts (TM_from_str "1RB1LF_1LC---_1RG0RD_1RA1RE_1RF0LA_1LG0RC_1LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9950_03 : ~halts (TM_from_str "1RB1LF_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_9950_04 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RD1RC_1LE1RE_1RD1RB_---1LG_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_9950_05 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RE0LD_0LC0RG_1LF1RG_0LB---_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9950_06 : ~halts (TM_from_str "1RB1LF_1LC0LC_0LA0RD_1RE0LD_0RF---_0LG1RB_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RC_0RA0LD_1LE0RD_0LF---_0RG1LB_0LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9950_07 : ~halts (TM_from_str "1RB1LF_1LC0LC_0LA1RD_0RE0LC_1LC0RC_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9950_08 : ~halts (TM_from_str "1RB1LF_1LC0LC_0LE1RD_0LA0LB_1RF1LG_0RG---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RC_0RE1LD_0RA0RB_1LF1RG_0LG---_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9950_09 : ~halts (TM_from_str "1RB1LF_1LC0LC_0LG0RD_1RE0LD_0RF---_1LG1RB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RC_0RG0LD_1LE0RD_0LF---_1RG1LB_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_9950_10 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RF1LD_1LE---_1LB0RG_0RF1RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9950_11 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RA0RD_1LB0RE_0RB0LC_0LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RC_1LA0LD_1RB0LE_0LB0RC_0RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9950_12 : ~halts (TM_from_str "1RB1LF_1LC0LD_0LA1RD_0RE0LC_1LC0RC_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0RA1LD_0LE0RC_1RC0LC_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_9950_13 : ~halts (TM_from_str "1RB1LF_1LC0LD_0RD0LB_0RE1RD_1LF1RC_0LG---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_9950_14 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RE0LD_1LA0RE_0RB0RA_0LG---_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1LE0RD_1RA0LE_0LB0LA_0RG---_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.
