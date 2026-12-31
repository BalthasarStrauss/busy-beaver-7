(* SBC7_15781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15781_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF1RA_0RE0LD_0LB---_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15781_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF1RA_0RE0LD_0LB---_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15781_02 : ~halts (TM_from_str "1RB1LD_1LC1LA_---0LD_1RE0LG_0LB0RF_0LD0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_---0RD_1LE0RG_0RB0LF_0RD0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15781_03 : ~halts (TM_from_str "1RB1LD_1LC1LA_1LD0LD_0LE0RF_1RA0LB_0LB1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_1RD0RD_0RE0LF_1LA0RB_0RB1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_15781_04 : ~halts (TM_from_str "1RB1LD_1LC1LC_1LE0RA_0LE---_1RF1LG_0RG0RB_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RC_1RE0LA_0RE---_1LF1RG_0LG0LB_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15781_05 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LA1RD_0LF0RE_0LF1RB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RA1LD_0RF0LE_0RF1LB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15781_06 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LA1RD_0LF0RE_1LC1RB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RA1LD_0RF0LE_1RC1LB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15781_07 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LA1RD_0LG0RE_1LF1RB_0LA---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RA1LD_0RG0LE_1RF1LB_0RA---_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15781_08 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0RD_1RF1LE_0LF1LG_0RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0LD_1LF1RE_0RF1RG_0LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_15781_09 : ~halts (TM_from_str "1RB1LD_1LC1LD_0RE0RB_1LE1RC_0LF0RD_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0LE0LB_1RE1LC_0RF0LD_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15781_10 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LB1RC_0RE0LA_1RG0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_1RB1LC_0LE0RA_1LG0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15781_11 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LF1RD_0LG0RE_1LF1RB_0LA---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_1RF1LD_0RG0LE_1RF1LB_0RA---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15781_12 : ~halts (TM_from_str "1RB1LD_1LC1LE_0LE0LD_0LB1RD_0LF0RG_1RA1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_0RE0RD_0RB1LD_0RF0LG_1LA1LB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D F B [1] [0] [1;0] [0] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15781_13 : ~halts (TM_from_str "1RB1LD_1LC1LE_0LE0RA_0LB0LG_0LF0RE_1RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_0RE0LA_0RB0RG_0RF0LE_1LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_15781_14 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RB1RD_---0LB_1LF0LG_1RG1RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_0LB1LD_---0RB_1RF0RG_1LG1LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.
