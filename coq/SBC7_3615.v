(* SBC7_3615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3615_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RF0LD_1RE0LA_0RB0LG_0RE1LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3615_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RF1LA_---1LC_1LC1RG_1RE0RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3615_02 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1LD_0LE1LF_0RA1LD_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_---1RD_0RE1RF_0LA1RD_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111 d1=100 d1a=- *)
Lemma sbc7_3615_03 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1LD_0RE1LG_1RA0LF_1LG0RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_---1RD_0LE1RG_1LA0RF_1RG0LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_3615_04 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1RD_1RA1LA_0RF1LF_0LD0RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_3615_05 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1RD_1RG1LA_0RF1LF_0LD0RG_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3615_06 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LA1LD_0LE0LF_0RA1LD_0RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RA1RD_0RE0RF_0LA1RD_0LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3615_07 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1LA1LG_0RF0RA_1RB1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1RA1RG_0LF0LA_1LB1LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111 d1=100 d1a=- *)
Lemma sbc7_3615_08 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD1LD_1LA1LG_1RA0RF_1RB0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD1RD_1RA1RG_1LA0LF_1LB0RC_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3615_09 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LE0LD_1LC1RB_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3615_10 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LE0LD_1LC1RD_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3615_11 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LE1LD_0RD1RA_1RF1LC_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3615_12 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LE1LD_0RD1RA_1RG0RF_0LB---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3615_13 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RA1LD_0LC1LF_0RA1LD_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LA1RD_0RC1RF_0LA1RD_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_3615_14 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RA1LD_0LC1LF_0RA1LD_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LA1RD_0RC1RF_0LA1RD_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
