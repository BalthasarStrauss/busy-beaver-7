(* BSIM7_17158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26603058763880 ops=23836287 p=12 *)
Lemma bsim_17158_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD0LG_0LE0LD_1LF1LD_1LA---_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23836303). vm_cast_no_check (eq_refl (Some true)). Qed.
