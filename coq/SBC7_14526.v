(* SBC7_14526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14526_00 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0LA_0LF0LE_0RF1LC_1RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD0RA_0RF0RE_0LF1RC_1LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14526_01 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0LA_0RD0LE_0RF1LC_1RE---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RG_1RD0RA_0LD0RE_0LF1RC_1LE---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14526_02 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RE_1RA1LE_1RG0LF_1LD0LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14526_03 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RF_1LF0LE_---0LD_1RB0LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RG_1RD0LF_1RF0RE_---0RD_1LB0RG_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_14526_04 : ~halts (TM_from_str "1RB0RA_1RC1LG_1RD0LC_1RE0RB_0RF---_1LF0LB_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RG_1LD0RC_1LE0LB_0LF---_1RF0RB_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] [0;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_14526_05 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_0LG0LE_1LA0LF_0LC1LD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_14526_06 : ~halts (TM_from_str "1RB0RA_1RC1RB_1RD0LG_0RE0RF_1LF1RC_0LC---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14526_07 : ~halts (TM_from_str "1RB0RA_1RC1RC_1RD1LA_1LE0LB_0LC1LF_0LG0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LC_1LD1RA_1RE0RB_0RC1RF_0RG0RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14526_08 : ~halts (TM_from_str "1RB0RA_1RC1RD_0RD0RA_0LE0RF_1LF0LG_1RC1LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14526_09 : ~halts (TM_from_str "1RB0RA_1RC1RD_0RD0RE_0LE0RF_1LF0LG_1RA1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_14526_10 : ~halts (TM_from_str "1RB0RA_1RC1RD_0RD1RG_0LE0LC_1LF1RC_1RA1LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14526_11 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0LB_0RA0LE_1LG1RF_0RE---_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14526_12 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0LB_0RA0LE_1LG1RF_0RE---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14526_13 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_0RA0LE_1LG1RF_0RE---_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14526_14 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_0RA0LE_1LG1RF_0RE---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
