(* SBC7_9532.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9532) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9532_00 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9532_01 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LG1RD_1LE0LC_1RF0LF_1LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RG1LD_1RE0RC_1LF0RF_1RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9532_02 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RD0RC_1LE1RC_0LB---_0LG1LE_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0LD0LC_1RE1LC_0RB---_0RG1RE_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_9532_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RD1RC_1LE0RG_0LB---_1LC0LA_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_9532_04 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RD1RC_1LE1RF_0LB---_1LG0LA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9532_05 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LA0LD_0RE---_0LC0RF_0RG1RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RA0RD_0LE---_0RC0LF_0LG1LE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9532_06 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LA0LD_0RE---_0LC0RG_1LB1RE_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RA0RD_0LE---_0RC0LG_1RB1LE_0LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9532_07 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LD1RD_0RF1LA_0LF0LG_1RC0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RD1LD_0LF1RA_0RF0RG_1LC0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9532_08 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LE0LD_0LC---_1RB0RG_0LE1RE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RE0RD_0RC---_1LB0LG_0RE1LE_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9532_09 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RF0RD_0RF1LE_1RA0LB_0RE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9532_10 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LA1RD_---0RB_0LF1RG_0RB0LC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RA1LD_---0LB_0RF1LG_0LB0RC_0LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9532_11 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LA1RD_---0RE_0LF1RB_0RB0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RA1LD_---0LE_0RF1LB_0LB0RC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_9532_12 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LE0LD_1LB0LB_1RF0RE_0RA1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RE0RD_1RB0RB_1LF0LE_0LA1LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;0;1;1] [1;1;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9532_13 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9532_14 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LA0LD_1LB1LF_0LE0RA_---0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1RA0RD_1RB1RF_0RE0LA_---0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
