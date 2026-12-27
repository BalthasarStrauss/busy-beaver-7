(* BSIM7_9746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142974618113425 ops=42773206 p=7 *)
Lemma bsim_9746_00 : halts (TM_from_str "1RB---_1LC0RB_0LE0LD_1LB1LF_1RA1RF_0LG0RG_0LA0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 42773222). vm_cast_no_check (eq_refl (Some true)). Qed.
