(* SBC7_20143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_20143_00 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1LB1LF_0LG0RB_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20143_01 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1RB0LF_0RC0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20143_02 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1RB0LF_0RC0LB_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20143_03 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1RB0LF_0RC0LF_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20143_04 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1RB0LF_0RC0LF_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20143_05 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1RF0LF_0RC0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20143_06 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1RF0LF_0RC0LB_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20143_07 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1RF0LF_0RC0LF_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20143_08 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RB_0LE0RB_0RF1LC_0LA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1LB_0RE0LB_0LF1RC_0RA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20143_09 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD0RC_1LE1RC_---0LF_0LA1LB_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1LD0LC_1RE1LC_---0RF_0RA1RB_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_20143_10 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0RF_1LE1LG_1RF0LB_1RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20143_11 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD1RG_1LE0LB_1RC0LF_0RC1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20143_12 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD0RE_0LE---_1RA0LF_1LG0LC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_20143_13 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RF_1LE0LD_0LF0LD_1RA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010110 d1=011010 d1a=- *)
Lemma sbc7_20143_14 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RG_1LE0LF_1RF0LD_0LC0LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [0;0;1] [0] [0;1;0;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.
