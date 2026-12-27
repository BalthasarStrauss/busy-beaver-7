(* BSIM7_5156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67484077121 ops=29720142 p=4 *)
Lemma bsim_5156_00 : halts (TM_from_str "1RB0RB_1RC0LE_1RD1LG_1LB0LF_---0LF_1RB1LD_0RA1RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 29720158). vm_cast_no_check (eq_refl (Some true)). Qed.
