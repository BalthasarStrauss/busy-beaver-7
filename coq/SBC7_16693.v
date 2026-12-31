(* SBC7_16693.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16693) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_16693_00 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LE1LD_0RA0LE_1RF0LB_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16693_01 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LF0LD_1LA0RB_1RA1RG_0RA1LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16693_02 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RB1RD_1LE1RG_1RA0LF_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16693_03 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RD1LB_0RA0LF_0RG0LA_0RD0RF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16693_04 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RD1LB_0RA1LF_0RG0LA_0RA0RF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_16693_05 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RD1LD_0RE0LB_1RG1LF_1LG---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_1LD1RD_0LE0RB_1LG1RF_1RG---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16693_06 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1LD_0RB0LG_1RF---_1LD0RD_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16693_07 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1LD_0RB0LG_1RF---_1LD0RD_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16693_08 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1RD_0LE---_0RF0LE_1LB1RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16693_09 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16693_10 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RF1RD_1LB1LG_0RF0LD_0RD0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16693_11 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RG0LD_1LE---_1RF0LB_1LC0LA_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_1LG0RD_1RE---_1LF0RB_1RC0RA_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_16693_12 : ~halts (TM_from_str "1RB1RC_0LC0RF_0LE0RD_1LB0LB_1LF1LA_0RA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LF_0RE0LD_1RB0RB_1RF1RA_0LA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16693_13 : ~halts (TM_from_str "1RB1RC_0LC0RF_0LF0RD_1LE---_0LC0LG_1RG1RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16693_14 : ~halts (TM_from_str "1RB1RC_0LC0RF_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LF_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
