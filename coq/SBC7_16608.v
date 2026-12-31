(* SBC7_16608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16608_00 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_0LE1LC_1RC1LC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16608_01 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RG0LD_1LE1LC_1RB1RC_0RA0RE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16608_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE0RA_1RF1LC_1LG1LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16608_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE0RA_1RF1LC_1LG1RD_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16608_04 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LF0RD_0RB0LE_0RB---_1RE0LD_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16608_05 : ~halts (TM_from_str "1RB1RA_1RC---_0LD0RE_1RE1LC_0RF0LB_1LC1RG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16608_06 : ~halts (TM_from_str "1RB1RA_1RC---_0LD0RF_1LE1RD_1RA1LC_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16608_07 : ~halts (TM_from_str "1RB1RA_1RC---_0LD0RF_1RF1RE_1LC1RG_0RE0LE_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_16608_08 : ~halts (TM_from_str "1RB1RA_1RC---_1RD1LA_1RE0LF_1LD0RG_1LE0LD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1LD1RA_1LE0RF_1RD0LG_1RE0RD_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F D [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16608_09 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD---_1LE0RG_1RD0LF_1LD0LE_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RA_1LD---_1RE0LG_1LD0RF_1RD0RE_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16608_10 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0LE_1LC0RF_1LD0LC_1LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RA_1LD0RE_1RC0LF_1RD0RC_1RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16608_11 : ~halts (TM_from_str "1RB1RA_1RC0LB_1LD1RF_1LB1RE_1LD0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16608_12 : ~halts (TM_from_str "1RB1RA_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16608_13 : ~halts (TM_from_str "1RB1RA_1RC0LC_0RD0LC_1LE1RF_0LB1RA_0RG---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16608_14 : ~halts (TM_from_str "1RB1RA_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
