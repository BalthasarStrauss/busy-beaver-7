(* BSIM7_10282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130388908273647 ops=43896956 p=12 *)
Lemma bsim_10282_00 : halts (TM_from_str "1RB---_0RC0RD_1RD0LA_1LE0RG_0LF0LE_1RB1RD_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43896972). vm_cast_no_check (eq_refl (Some true)). Qed.
