(* SBC7_18725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18725_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA1RE_0LE0RA_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA1LE_0RE0LA_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18725_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LC1RB_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18725_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LC1RD_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18725_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG1LD_0LE0RD_1RF0LA_0RA1RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18725_04 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA0RD_1RE0LD_0RB1LC_1RG0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18725_05 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18725_06 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_0LB1LF_1LD0RA_0RE0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18725_07 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_0LB1LG_1LD0RA_0RE0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18725_08 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_0LB1LG_1LD0RA_0RE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18725_09 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RF0LD_0LE---_1LB1LF_1RG0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18725_10 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE1RD_1RF0RA_1LC1RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18725_11 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_---0RE_0LF1RA_0RB1LC_1LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18725_12 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_---0RE_1LC1RA_0RB1LC_1LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18725_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_---0RE_1LC1RA_0RE1LC_1LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18725_14 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LA1RD_0RA0RE_1RC0RC_1LA1RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
