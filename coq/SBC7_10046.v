(* SBC7_10046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10046_00 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LE1LD_0LC0RF_0RA1LF_1RG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RE1RD_0RC0LF_0LA1RF_1LG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10046_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LF0LD_1RE---_0LA0RB_1RE0LB_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RF0RD_1LE---_0RA0LB_1LE0RB_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10046_02 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LF0LD_1RE---_0LA0RB_1RE0LB_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RF0RD_1LE---_0RA0LB_1LE0RB_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10046_03 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD0LD_0RB1LE_0RA0RD_0LC---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10046_04 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0LD_0RB1LC_---1RA_0RE0LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10046_05 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0LD_0RB1LC_1RB1RA_---0LC_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10046_06 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0RD_1RG0RB_---0LA_0LG1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10046_07 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0RD_1RG0RB_---0LA_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10046_08 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0RD_1RG0RB_---0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_10046_09 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RB_0RE0RD_1LF1RA_0LG0RG_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10046_10 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RE_1RE1LC_0RF0LB_1RA1RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10046_11 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RE_1RE1LC_0RF0LB_1RA1RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10046_12 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RE_1RE1LC_0RF0LB_1RA1RG_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10046_13 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RE_1RE1LC_0RF0LB_1RA1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10046_14 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RE_1RE1LC_0RF0LB_1RA1RG_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
