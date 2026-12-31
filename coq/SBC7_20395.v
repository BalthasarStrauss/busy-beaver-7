(* SBC7_20395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20395_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1LD0RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20395_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1LD0RA_0RE1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20395_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1LG0RA_0RE1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20395_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1RG0RA_0RE1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_20395_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1RD_0LB1LD_0LF0RA_0LE0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B A [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20395_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RG0LD_0LE---_1LF1LA_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LG0RD_0RE---_1RF1RA_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_20395_06 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF1LD_0RE0RE_0RA0LB_1RA1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20395_07 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RD0LC_1LE1RF_0LB---_1LD1RA_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20395_08 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RD0LC_1LE1RF_0LB---_1RA1LA_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20395_09 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LF1RD_---0LE_0RA0LC_1RB0LB_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_1RF1LD_---0RE_0LA0RC_1LB0RB_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20395_10 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LF1RD_---0LE_0RA0LC_1RG0LB_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_1RF1LD_---0RE_0LA0RC_1LG0RB_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20395_11 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RD0RD_0RB0LE_0LF1LA_0RG---_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20395_12 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_1LB---_0RD1LF_1RA1LF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20395_13 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_1LB---_1LC1LF_1RA1LF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20395_14 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RF0LD_1LE1RG_0LC0LE_0RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_1LF0RD_1RE1LG_0RC0RE_0LA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
