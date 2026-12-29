(* BSIM7_12439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62683406569204 ops=21609684 p=12 *)
Lemma bsim_12439_00 : halts (TM_from_str "1RB1RE_1LC0RC_0RA1RD_0RG1LE_1LF0LE_1RB0LA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21609700). vm_cast_no_check (eq_refl (Some true)). Qed.
