(* SBC7_14665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14665_00 : ~halts (TM_from_str "1RB0RC_1LC0RD_0RD0LD_1LE1RF_1LA1LG_0RE1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14665_01 : ~halts (TM_from_str "1RB0RC_1LC0RD_1LE1LD_1RA1LG_0RF---_1LF0LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_1RE1RD_1LA1RG_0LF---_1RF0RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_14665_02 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RB0LD_1RA1RE_0LF0RG_1LD1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14665_03 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RF1LD_0RE0LG_---1LF_1RA0RF_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14665_04 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RF1LD_1RE0LG_---0RC_1RA0RF_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14665_05 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LA1LD_0RB---_1LG1RF_0LG0RA_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_0RA1RD_0LB---_1RG1LF_0RG0LA_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14665_06 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD1LC_1LA0LB_1RF1RG_0RB0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14665_07 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LE0LD_1LE0LG_1LF0RF_1LA1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_0RE0RD_1RE0RG_1RF0LF_1RA1LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14665_08 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RB1LD_1LC0LG_1LF1LA_0LA---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_0LB1RD_1RC0RG_1RF1RA_0RA---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14665_09 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LA0LD_1LE---_0LF0RG_0RB0LC_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1RA0RD_1RE---_0RF0LG_0LB0RC_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14665_10 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LA0LD_1LE---_0LF0RG_0RB0LC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1RA0RD_1RE---_0RF0LG_0LB0RC_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14665_11 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LE0LD_0LC1LG_0RF0LA_1RB1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1RE0RD_0RC1RG_0LF0RA_1LB1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14665_12 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF1LD_0RE1RA_0RF0LB_0LG0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14665_13 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF1LD_0RE1RA_0RF0LB_1LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14665_14 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF1LD_0RE1RA_0RF0LB_1LG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
