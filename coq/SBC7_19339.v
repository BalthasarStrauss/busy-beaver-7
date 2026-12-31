(* SBC7_19339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19339_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_0LE---_1RF1LG_0RC0LF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RF0RD_0RE---_1LF1RG_0LC0RF_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19339_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_0LE---_1RF1LG_0RC1LF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RF0RD_0RE---_1LF1RG_0LC1RF_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19339_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF1LD_0LE0RF_0RB1LC_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RF1RD_0RE0LF_0LB1RC_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19339_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA1LD_1LE---_1LF0RF_1LB0LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LA1RD_1RE---_1RF0LF_1RB0RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19339_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA1LD_1LE1LC_1LF0RF_0RA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LA1RD_1RE1RC_1RF0LF_0LA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19339_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RB1LD_1LE1LB_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LB1RD_1RE1RB_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19339_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RC1LD_1LE0RB_1LF0RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LC1RD_1RE0LB_1RF0LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19339_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE---_1RF1LG_0RC1LF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LF0RD_0RE---_1LF1RG_0LC1RF_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G F [0] [1] [1;0;1] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19339_08 : ~halts (TM_from_str "1RB1LA_1LC1LC_0RE0LD_1RE0LA_0RF0LG_0LA1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19339_09 : ~halts (TM_from_str "1RB1LA_1LC1LC_0RE0LD_1RE0LA_0RF0LG_1LA1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19339_10 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LE0LD_0LC1RG_1LF0LA_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RD_1RE0RD_0RC1LG_1RF0RA_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19339_11 : ~halts (TM_from_str "1RB1LA_1LC1LD_1RG0RA_1LF0LE_1LF---_1RG0LG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RD_1LG0LA_1RF0RE_1RF---_1LG0RG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19339_12 : ~halts (TM_from_str "1RB1LA_1LC1LF_0RA0LD_1LE0RA_1LB0LG_---1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_0LA0RD_1RE0LA_1RB0RG_---1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19339_13 : ~halts (TM_from_str "1RB1LA_1LC1LF_0RA0LD_1LE0RC_0LF0LG_0RA1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_0LA0RD_1RE0LC_0RF0RG_0LA1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19339_14 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RE1RD_1LA0RC_1LB1LF_0LA0LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_0LE1LD_1RA0LC_1RB1RF_0RA0RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
