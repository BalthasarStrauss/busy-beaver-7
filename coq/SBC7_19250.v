(* SBC7_19250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19250_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RF1RD_0RF1LE_1LC0LE_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_19250_01 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LE0RD_1RA1RC_1LF1RE_0LA0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19250_02 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LF1LD_0RE---_0RA0LF_1LA1RE_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19250_03 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LF1LD_0RE0RE_0RA0LB_1RA1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19250_04 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19250_05 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19250_06 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19250_07 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LF1LD_0LE0LE_1LB---_1RA0LB_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RF1RD_0RE0RE_1RB---_1LA0RB_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19250_08 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LF1LD_0LE0LE_1LB---_1RA0LB_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RF1RD_0RE0RE_1RB---_1LA0RB_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19250_09 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LF1LD_0LE0RC_1LB---_1RA0LB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RF1RD_0RE0LC_1RB---_1LA0RB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19250_10 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LF1LD_0LE0RC_1LB---_1RA0LB_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RF1RD_0RE0LC_1RB---_1LA0RB_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19250_11 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LF1LD_1RC0LE_1LB---_1RA0LB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RF1RD_1LC0RE_1RB---_1LA0RB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19250_12 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LF1LD_1RC0LE_1LB---_1RA0LB_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RF1RD_1LC0RE_1RB---_1LA0RB_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19250_13 : ~halts (TM_from_str "1RB0RG_1LC0RG_1RD0RD_0RB0LE_0LF1LA_0RG---_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19250_14 : ~halts (TM_from_str "1RB0RG_1LC1LA_1LE1RD_0RF1LE_1RF0LE_0LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
