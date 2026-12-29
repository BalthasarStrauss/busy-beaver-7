(* SBC7_3917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_3917_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LA_0LE0RA_1LF1RE_0LB0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3917_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LA_0LE0RB_1LA1RE_1LD---_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3917_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LA_0LE0RB_1LA1RE_1LD---_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_3917_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LC_1RE1RA_0LC---_1RG1LF_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_3917_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LE_0LC---_0LE1RF_1LA1LB_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3917_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LE_0LC---_1RA0LF_1RG1LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3917_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LE_0LC---_1RE0LF_1RG1LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3917_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LF_1RE0LG_1LF1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_3917_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RA_1RE1LD_1RF0RA_1LA1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3917_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_0LD---_1RE1LA_1RF0RE_1LD1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3917_10 : ~halts (TM_from_str "1RB0LF_0RC1LA_0LD1LD_1RE---_1RF0RE_1LB1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3917_11 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0LG_1LE1RF_0RB1RA_1RC1LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3917_12 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RD_0LE0RG_1RB1LA_1LC0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0LD_0RE0LG_1LB1RA_1RC0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3917_13 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RD_0LE0RG_1RB1LE_1LC0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0LD_0RE0LG_1LB1RE_1RC0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3917_14 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RD_0LE0RG_1RG1LA_1LC0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0LD_0RE0LG_1LG1RA_1RC0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
