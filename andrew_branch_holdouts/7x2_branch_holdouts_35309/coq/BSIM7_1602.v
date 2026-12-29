(* BSIM7_1602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1028487376 ops=3377760 p=9 *)
Lemma bsim_1602_00 : ~ halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1RD0LE_0LG1LA_1RA1RF_0RE0LC") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 3377776). vm_cast_no_check (eq_refl (Some false)). Qed.
