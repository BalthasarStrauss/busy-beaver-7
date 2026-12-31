(* SBC7_19889.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19889) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19889_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LF1LD_0LE0RA_0RB0LG_1RB0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RF1RD_0RE0LA_0LB0RG_1LB0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19889_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LG1RB_1RE0RA_0LA0RC_0LE0LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RG1LB_1LE0LA_0RA0LC_0RE0RC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19889_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_---1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19889_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_---1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19889_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_1RB1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19889_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA0LD_1RA1LE_0RE0LF_1LC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19889_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA1LA_1RE1LA_0LA1RG_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19889_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19889_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LD_0RE1RG_1LF1RC_0LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19889_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LA_0LA0RC_0LC1LD_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RA_0RA0LC_0RC1RD_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19889_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---1RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19889_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---1RG_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19889_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19889_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0LG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19889_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LE1LG_1RB1LA_0LD0LD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RE1RG_1LB1RA_0RD0RD_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
