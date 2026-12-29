(* SBC7_4952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_4952_00 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LD1RC_1LA1LE_1LF0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LG_0RD1LC_1RA1RE_1RF0RD_1LA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4952_01 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LF1RD_0RE1LD_1LC1RA_1LD1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4952_02 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LF1RD_0RE1LD_1LC1RA_1LG1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4952_03 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LF1RD_0RE1LD_1LC1RA_1RA1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4952_04 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LF1RD_0RE1LD_1LC1RA_1RB1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4952_05 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LF1RD_0RE1LD_1LC1RA_1RD1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4952_06 : ~halts (TM_from_str "1RB0RB_0LC1RG_0RA1LD_0RE0RB_1LB1LF_0LE---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4952_07 : ~halts (TM_from_str "1RB0RB_0LC1RG_0RA1LD_0RE1LC_1LB1LF_0LE---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4952_08 : ~halts (TM_from_str "1RB0RB_0LC1RG_0RA1LD_0RE1LG_1LB1LF_0LE---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4952_09 : ~halts (TM_from_str "1RB0RB_0LC1RG_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LG_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4952_10 : ~halts (TM_from_str "1RB0RB_0LC1RG_0RF1LD_1LE0LA_0LF1LE_1RA---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4952_11 : ~halts (TM_from_str "1RB0RB_0LC1RG_0RF1LD_1RE0LA_0LF1LE_1RA---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4952_12 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LA0RD_1LE1RA_0LF0LE_1RG1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LG_1RA0LD_1RE1LA_0RF0RE_1LG1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4952_13 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RD0LD_1LE---_0LF1LE_1RA1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4952_14 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RF0LD_1RE0LG_1LF0RF_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
