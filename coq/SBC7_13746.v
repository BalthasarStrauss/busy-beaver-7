(* SBC7_13746.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13746) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13746_00 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1RA_0RE0RC_1RF0LG_0LE1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13746_01 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB0RE_0RC0LG_1RF---_1RA0RD_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13746_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB0RF_1LE0RA_0LB0LE_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RB0LF_1RE0LA_0RB0RE_1LB0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13746_03 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1LE_0LE1LA_1LF0RG_1RE---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1RE_0RE1RA_1RF0LG_1LE---_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13746_04 : ~halts (TM_from_str "1RB0LD_1RC0LB_0LA1RC_1LE0RD_1LF---_1LB0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RB_0RA1LC_1RE0LD_1RF---_1RB0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_05 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA---_1RE0RC_0RF0LG_1RA1RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_06 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA---_1RE0RC_0RF1LG_0LB1RD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_07 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA---_1RE0RC_0RF1LG_0LB1RD_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_08 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA---_1RE0RC_0RF1LG_1RA1RD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_09 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA---_1RE0RC_0RF1LG_1RA1RD_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_10 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA---_1RF0RE_1LA0RF_0RG1LD_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_11 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0LE_0RF1RE_0LB0RG_0LA0RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_12 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0LF_1RE0RC_1RC1LF_---0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_13 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0LF_1RE0RC_1RC1LF_---0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13746_14 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0LG_0RF1RE_0LB---_0LA0RB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
