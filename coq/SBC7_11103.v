(* SBC7_11103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_11103_00 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD0RA_1LE1LD_1RC1LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD0LA_1RE1RD_1LC1RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_11103_01 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RA_1RE---_0LF0LF_1RA0LG_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11103_02 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RE0RD_1LE---_0LF1RA_1LA1LG_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11103_03 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG0LD_---1LE_0LF1LB_1LC0RC_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11103_04 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG0LD_---1LE_0LF1LB_1LC0RC_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11103_05 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG0LD_---1LE_0LF1LB_1LC0RC_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11103_06 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG0RD_1LE---_0LF1RC_0RA1LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11103_07 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG1RD_1LE---_1RG0LF_1LA1LE_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11103_08 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG1RD_1LE---_1RG0LF_1LA1LE_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11103_09 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG1RD_1LE---_1RG0LF_1LA1LE_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11103_10 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG1RD_1LE---_1RG0LF_1LA1LE_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11103_11 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG1RD_1LE---_1RG0LF_1LA1LE_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11103_12 : ~halts (TM_from_str "1RB1RC_1LB1RC_1LE0RD_0RC0RA_1LF1RF_0LA1LG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11103_13 : ~halts (TM_from_str "1RB1RC_1LB1RC_1RF1LD_0LF0LE_0LC1LA_1RD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11103_14 : ~halts (TM_from_str "1RB1RC_1LB1RC_1RF1LD_0RA0LE_0LC1LA_1RD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.
