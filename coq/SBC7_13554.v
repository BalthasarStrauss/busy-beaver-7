(* SBC7_13554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13554_00 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB0RF_1RB0LE_0RC0LA_1RG---_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_13554_01 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1RF_0LE0LB_1LC---_1RA1LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB1LF_0RE0RB_1RC---_1LA1RG_0LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B D [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_13554_02 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1RF_1LE0LB_1LC---_1RA1LG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB1LF_1RE0RB_1RC---_1LA1RG_1LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B D [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13554_03 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1RF_1RG0RE_0LC1LG_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13554_04 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1RA_1LE1RF_0LB1LB_0RG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13554_05 : ~halts (TM_from_str "1RB0LC_1RC0LE_0RD1LB_1LB1RE_0RG1RF_0LA---_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13554_06 : ~halts (TM_from_str "1RB0LC_1RC0LE_0RD1LF_0RE0RF_1LF1RB_0LG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13554_07 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1LG_1LE1LB_1LF0LE_0LA---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1RG_1RE1RB_1RF0RE_0RA---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13554_08 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1RG_1LB0LA_0RB1LF_1RD0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13554_09 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1RG_1LB0LA_0RB1LF_1RF0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13554_10 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0LD_0RE1RC_1RF0RE_1RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13554_11 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0LD_0RE1RC_1RF0RG_1RA1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13554_12 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0LD_0RE1RG_1RF0RE_1RA1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13554_13 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE---_0RF0RF_0RB0LG_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G F D [0] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13554_14 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD---_0LE1LD_1RE1RF_0RA0RG_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
